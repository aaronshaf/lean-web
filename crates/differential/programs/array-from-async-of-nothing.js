// mode: strict
Array.fromAsync(0).then((value) => log('fulfilled', value), (error) => log('rejected', error));
